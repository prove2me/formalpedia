-- Prove2me | Theorems.hex_d4.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_ld_loc
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_ld_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:38:03.850484+00:00
-- url     : https://prove2.me/theorems/d4ea2443-8155-5672-a5e3-fe787c5fa7ff
-- title:
--   Smooth Transfer Regularity: gp ld loc
-- statement:
--   The Smooth Transfer Regularity construction uses the gp ld loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L245-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L245-L253

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_ld_loc {f f₂ : B.Mat k r → E} {V : Set (B.Mat k r)} (hV : IsOpen V)
    (h : ∀ x ∈ V, x ∈ B.GV k r → f x = f₂ x) {X : B.Mat k r} (hX : X ∈ JfS.lieOf (Nset k r))
    {g : B.Mat k r} (hg : g ∈ B.GV k r) (hgV : g ∈ V) : Q.LdV X f g = Q.LdV X f₂ g := by sorry
