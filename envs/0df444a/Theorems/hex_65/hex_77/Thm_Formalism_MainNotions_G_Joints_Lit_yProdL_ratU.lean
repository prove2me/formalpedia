-- Prove2me | Theorems.hex_65.hex_77.Thm_Formalism_MainNotions_G_Joints_Lit_yProdL_ratU
-- name    : Formalism.MainNotions.G.Joints.Lit.yProdL_ratU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:25.298133+00:00
-- url     : https://prove2.me/theorems/6577933b-e621-515c-9920-dcd928cf98e5
-- title:
--   Lit: y Prod L rat U
-- statement:
--   The Lit construction uses the y Prod L rat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsLit.lean#L354-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsLit.lean#L354-L378

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G IsDedekindDomain NumberField Formalism.MainNotions.G.LatticeSystems
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
variable {D : D7}

theorem Formalism.MainNotions.G.Joints.Lit.yProdL_ratU {p : ℕ} (G : GAtP p) {V : Type*} (φ : V → G.Fn) (yL : Fin G.P.nV → V → V)
    (ε : Fin G.P.nV → G.Oˣ) (h : ∀ v x, G.yv v (φ x) = (ε v : G.O) • φ (yL v x)) (m : ℕ) (vs : List (Fin G.P.nV))
    (x : V) :
    yProdL G vs m (φ x) = (((vs.map (fun v => ε v ^ m)).prod : G.Oˣ) : G.O) •
      φ ((vs.map (fun v => (yL v)^[m])).foldr (fun f g => f ∘ g) id x) := by sorry
