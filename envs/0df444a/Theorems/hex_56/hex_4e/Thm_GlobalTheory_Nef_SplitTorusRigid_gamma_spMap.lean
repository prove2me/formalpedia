-- Prove2me | Theorems.hex_56.hex_4e.Thm_GlobalTheory_Nef_SplitTorusRigid_gamma_spMap
-- name    : GlobalTheory.Nef.SplitTorusRigid.gamma_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:42.173339+00:00
-- url     : https://prove2.me/theorems/564e5e04-ff9e-5229-86f2-fc146228292e
-- title:
--   Split Torus Rigid: gamma sp Map
-- statement:
--   The Split Torus Rigid construction uses the gamma sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusRationalSquaringPathsRigidCharZero.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusRationalSquaringPathsRigidCharZero.lean#L22-L25

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeEqZeroOfSqDvd
import Definitions.hex_77.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatIffExistsRatFunc
import Definitions.hex_24.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusRationalSquaringPathsRigidCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
open GlobalTheory.Nef.SplitTorusRigid

theorem GlobalTheory.Nef.SplitTorusRigid.gamma_spMap {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (y : Γ(Sp R, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom ((spMap f).appTop.hom y) =
      f ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom y) := by sorry
