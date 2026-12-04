-- Prove2me | Theorems.hex_81.hex_98.Thm_Formalism_L2_Col_ciExtM_maps
-- name    : Formalism.L2.Col.ciExtM_maps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:22.671926+00:00
-- url     : https://prove2.me/theorems/8198f690-d6b9-5b02-9548-36b27879dcf6
-- title:
--   Col: ci Ext M maps
-- statement:
--   The Col construction uses the ci Ext M maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L683-L699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L683-L699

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

theorem Formalism.L2.Col.ciExtM_maps {n c : ℕ} (hq0 : (q : E) ≠ 0) (A : Matrix (Fin n) (Fin n) E) (e : ℕ → ℤ)
    (he : ∀ l l' : Fin n, IntAt P (A l l' * (q : E) ^ (e l'.1 - e l.1))) (v : Sp E (n + c))
    (hv : v ∈ LocE.sclLat P q (n + c) e) : (ciExtM c A).mulVec v ∈ LocE.sclLat P q (n + c) e := by sorry
