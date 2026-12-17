-- Prove2me | Theorems.hex_d1.hex_fb.Thm_GlobalTheory_TorusSat_lieCongr_of_retraction
-- name    : GlobalTheory.TorusSat.lieCongr_of_retraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:57:42.194486+00:00
-- url     : https://prove2.me/theorems/d1fbc4f5-29ad-53f5-8c8a-c132bdc0b178
-- title:
--   Torus Sat: lie Congr of retraction
-- statement:
--   The Torus Sat construction uses the lie Congr of retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusSaturatedStatement.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusSaturatedStatement.lean#L26-L34

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_f4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLieAlgebraCoordinateLinearEquivStatement
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusClosedImmersionGenericFromSpecialStatement
import Definitions.hex_ee.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLieAlgebraRetractionExistsStatement
import Definitions.hex_8c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSaturatedStatement
import Theorems.hex_75.hex_48.Thm_GlobalTheory_ArcTransport_GtRel_torus
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_ArcTransport_IsTransport_torus
import Theorems.hex_48.hex_c7.Thm_GlobalTheory_MatchRigid_IsTransport_torus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory GlobalTheory.TorusSat
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraMaps (torus lieMap lieAdd LieCongr IsLieLinear lieCoord IsSaturatedTorus TorusSaturated)

theorem GlobalTheory.TorusSat.lieCongr_of_retraction {R : Type} [CommRing R] {T G : Over (Spec (CommRingCat.of R))}
    [GrpObj T] [GrpObj G] (u : T ⟶ G) [IsMonHom u] (ρ : LieG G → LieG T) (hρ : IsLieLinear ρ)
    (hρu : ∀ x, ρ (lieMap u x) = x) (I : Ideal R) (x y : LieG T)
    (h : LieCongr G I (lieMap u x) (lieMap u y)) : LieCongr T I x y := by sorry
