-- Prove2me | Theorems.hex_b6.hex_cf.Thm_Formalism_L2_Col_heckeOperator_adjoint_conj
-- name    : Formalism.L2.Col.heckeOperator_adjoint_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:17:50.848803+00:00
-- url     : https://prove2.me/theorems/b6cf12f6-7693-5b29-8e4c-7d91bb41b1db
-- title:
--   Col: hecke Operator adjoint conj
-- statement:
--   The Col construction uses the hecke Operator adjoint conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AnisotropicOfPositiveDefinite.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AnisotropicOfPositiveDefinite.lean#L50-L56

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}

theorem Formalism.L2.Col.heckeOperator_adjoint_conj (c : DecoPts S E n ST SG) (h : S.Ok) (P : HeightOneSpectrum (𝓞 E)) (i : ℕ) (φ ψ : S.EqFun) :
    S.ip h ((heckeD c P.asIdeal i).op φ) ψ = S.ip h φ ((heckeD c (conjPrime₂ P).asIdeal i).op ψ) := by sorry
