-- Prove2me | Theorems.hex_6d.hex_12.Thm_GlobalTheory_GenTorsMap_qkExt_of_isPullF
-- name    : GlobalTheory.GenTorsMap.qkExt_of_isPullF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:32.561632+00:00
-- url     : https://prove2.me/theorems/6d1232e1-d04c-51a2-a7e4-ef5c8e26c836
-- title:
--   Gen Tors Map: qk Ext of is Pull F
-- statement:
--   The Gen Tors Map construction uses the qk Ext of is Pull F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GenericPartImagePullback.lean#L138-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GenericPartImagePullback.lean#L138-L148

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenTorsMap
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.GenTorsMap.qkExt_of_isPullF {D : DegPre R} {W : (Sp R).Opens} {ψW : PsiOn D W} {k : ℕ} {N : Over W.toScheme}
    {F F' : Type} [Field F] [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
    {x : Sp F ⟶ N.left} {x' : Sp F' ⟶ N.left} (e : x' = spMap f ≫ x) {p : QkPtW D W ψW k N}
    {q : QkPt D F k} {q' : QkPt D F' k} (h : QkPtW.IsPullF F x p q) (h' : QkPtW.IsPullF F' x' p q') :
    QkExt f q q' := by sorry
