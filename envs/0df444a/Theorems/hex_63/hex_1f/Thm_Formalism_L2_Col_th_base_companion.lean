-- Prove2me | Theorems.hex_63.hex_1f.Thm_Formalism_L2_Col_th_base_companion
-- name    : Formalism.L2.Col.th_base_companion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:54.613718+00:00
-- url     : https://prove2.me/theorems/631fe44f-9951-56ca-b8ac-bc21438c0c5f
-- title:
--   Col: th base companion
-- statement:
--   The Col construction uses the th base companion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThBaseCompanion.lean#L15-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThBaseCompanion.lean#L15-L62

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E}

theorem Formalism.L2.Col.th_base_companion (h : BasePi ST π) (pb : 𝓞 E) (hpb : algebraMap (𝓞 E) E pb = star (algebraMap (𝓞 E) E π)) :
    baseLb E n ST ⊔ Ideal.span {pb} • Submodule.span (𝓞 E)
      (dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST)) = stdLat E n := by sorry
