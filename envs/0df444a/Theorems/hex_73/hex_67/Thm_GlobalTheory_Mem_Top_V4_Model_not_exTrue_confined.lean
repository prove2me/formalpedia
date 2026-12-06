-- Prove2me | Theorems.hex_73.hex_67.Thm_GlobalTheory_Mem_Top_V4_Model_not_exTrue_confined
-- name    : GlobalTheory.Mem.Top.V4.Model.not_exTrue_confined
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:46.679217+00:00
-- url     : https://prove2.me/theorems/7367f3ba-04a6-5a42-afc7-1b07f18cc582
-- title:
--   Model: not ex True confined
-- statement:
--   The Model construction uses the not ex True confined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsStagesClauses.lean#L310-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsStagesClauses.lean#L310-L336

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable (hH : DC.HostExQ) (hLP : LevelPrime) (hSP : SmallPrimeOne) (h2b : StandardLattice.SiegelMassRatioCM)
include hH hLP hSP h2b

theorem GlobalTheory.Mem.Top.V4.Model.not_exTrue_confined {KP : ∀ B : Base, Fr B.toPre → Prop} (hK : KsCond KP) {Q : Slot}
    (g : Ctx → ∀ P : Pre, Fr P → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → Finset ℕ)
    (hQ : ∀ K X f T c, Q K X f T c → ∀ w ∈ c.Wt, X.B.places.resChar w ∈ g K X.B.toPre f X.B.KsC X.B.fixedCoefficientFieldInComplex) : ¬ ExTrue KP Q := by sorry
