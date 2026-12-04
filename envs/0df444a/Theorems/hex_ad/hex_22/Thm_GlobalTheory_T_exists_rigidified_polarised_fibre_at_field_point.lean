-- Prove2me | Theorems.hex_ad.hex_22.Thm_GlobalTheory_T_exists_rigidified_polarised_fibre_at_field_point
-- name    : GlobalTheory.T.exists_rigidified_polarised_fibre_at_field_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:51.394151+00:00
-- url     : https://prove2.me/theorems/ad2219a9-18ac-5808-b6d7-0129027306da
-- title:
--   T: exists rigidified polarised fibre at field point
-- statement:
--   The T construction uses the exists rigidified polarised fibre at field point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRigidifiedPolarisedFibreAtFieldPointStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRigidifiedPolarisedFibreAtFieldPointStatement.lean#L10-L11

import Mathlib
import Definitions.hex_60.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedPolarisedFibreAtFieldPoint
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedPolarisedFibreAtFieldPointStatement
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rigidified_polarised_fibre_at_field_point : Laws → Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Z : Scheme.{0}) (t : SAB H Z) (K : Type) [Field K] (x : Sp K ⟶ Z), PolAt t x → ∃ (A : PolAV (Sp K)) (φ : A.A.left ⟶ t.G.left) (w : LB.Iso A.L (t.PP.L.pull φ)) (ρ : LB.Gen (A.L.pull (eSec A.A))), RigPull A.A t.G x φ w ρ t.PP.rig := by sorry
