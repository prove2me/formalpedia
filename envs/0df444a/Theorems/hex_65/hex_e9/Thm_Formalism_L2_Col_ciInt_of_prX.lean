-- Prove2me | Theorems.hex_65.hex_e9.Thm_Formalism_L2_Col_ciInt_of_prX
-- name    : Formalism.L2.Col.ciInt_of_prX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:19:25.201211+00:00
-- url     : https://prove2.me/theorems/65e9aa68-2ef1-57e9-9b74-b4df1555366a
-- title:
--   Col: ci Int of pr X
-- statement:
--   The Col construction uses the ci Int of pr X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L899-L902
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L899-L902

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ciInt_of_prX {k₀ r0 t n c : ℕ} {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ Loc.prX (Loc.Cbe (LocE.JG P q k₀ r0 t n c) 1))
    (l l' : Fin n) : IntAt P (g (Pi.single l' 1) l) := by sorry
