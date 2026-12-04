-- Prove2me | Theorems.hex_84.hex_c4.Thm_Formalism_L2_Ker_Seam_vec_gmap
-- name    : Formalism.L2.Ker.Seam.vec_gmap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:47:25.023985+00:00
-- url     : https://prove2.me/theorems/84c46a98-cee1-5322-a39f-93a476baa7e4
-- title:
--   Seam: vec gmap
-- statement:
--   The Seam construction uses the vec gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ChiLawAmbOf.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ChiLawAmbOf.lean#L22-L27

import Mathlib
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ChiLawAmbOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {D : D7} {X : Fields} (s : Seam D X)

theorem Formalism.L2.Ker.Seam.vec_gmap {n : ℕ} (γ : UF X.E n) (x : Sp X.E n) : s.vec (γ.1 x) = (s.matU γ).mulVec (s.vec x) := by sorry
