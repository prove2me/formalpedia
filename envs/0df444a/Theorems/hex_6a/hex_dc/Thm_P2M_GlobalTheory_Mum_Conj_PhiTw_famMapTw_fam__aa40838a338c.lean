-- Prove2me | Theorems.hex_6a.hex_dc.Thm_P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_fam__aa40838a338c
-- name    : P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_fam__aa40838a338c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:28.444195+00:00
-- url     : https://prove2.me/theorems/6adc9e8c-e944-585d-813b-b5171f80a69c
-- title:
--   P2 M Global Theory Mum Conj Phi Tw fam Map Tw fam  aa40838a338c: P2 M Global Theory Mum Conj Phi Tw fam Map Tw fam  aa40838a338c
-- statement:
--   The P2 M Global Theory Mum Conj Phi Tw fam Map Tw fam  aa40838a338c construction uses the P2 M Global Theory Mum Conj Phi Tw fam Map Tw fam  aa40838a338c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean#L33-L35

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistBijective
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OperatorRelationPullbackGaloisAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj GlobalTheory.Mum.Conj.PhiTw
open GlobalTheory.FieldBaseChange GlobalTheory.Mum.Conj.FamBij
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_fam__aa40838a338c (D : DegPre R) (ρ : Kb R →ₐ[FractionRing R] Kb R) (β : D.X) (i : Fin 4) :
    (famMapTw D ρ).left ≫ DegPre.famφ D (Kb R) β i = DegPre.famφ D (Kb R) β i := by sorry

alias «GlobalTheory».«Mum».«Conj».«PhiTw».«famMapTw_famφ» := P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_fam__aa40838a338c
