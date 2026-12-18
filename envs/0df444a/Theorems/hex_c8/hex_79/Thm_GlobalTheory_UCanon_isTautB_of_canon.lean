-- Prove2me | Theorems.hex_c8.hex_79.Thm_GlobalTheory_UCanon_isTautB_of_canon
-- name    : GlobalTheory.UCanon.isTautB_of_canon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:26:02.093496+00:00
-- url     : https://prove2.me/theorems/c8790fa4-cd17-5909-8682-c5c9c3466d3b
-- title:
--   UCanon: is Taut B of canon
-- statement:
--   The UCanon construction uses the is Taut B of canon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyIsPointRigidTautologicalChart.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyIsPointRigidTautologicalChart.lean#L18-L26

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_2a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteOfRigidAtB
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalChartResidueFieldDimensionStatement
import Definitions.hex_f7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyHasPointRigidCoordinatesStatement
import Definitions.hex_f5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLocalInjectionsEqSamePointStatement
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenPartClassifiedMonomialBoundaryFamilyStatement
import Definitions.hex_03.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinatesStatement
import Definitions.hex_cd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalDataRigidAlongStratumStatement
import Definitions.hex_3b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyIsPointRigidTautologicalChart
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon

theorem GlobalTheory.UCanon.isTautB_of_canon : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), 1 ≤ Dw.p + Dw.q → IsPolFan H.bar (min Dw.p Dw.q) φ → NoSelfInt H.bar (min Dw.p Dw.q) φ → ∀ {k : Type} [Field k] {m e : ℕ} (C : MonoFam Xo c φ (ChartRing k m e)), Canon C → (∃ hm : C.m = m, ∀ i, C.s i = bdParam k m e (Fin.cast hm i)) → IsTautB C := by sorry
