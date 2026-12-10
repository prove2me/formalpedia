-- Prove2me | Theorems.hex_5f.hex_c4.Thm_GlobalTheory_LogKSDiv_KSBasis_ksbBasis_apply
-- name    : GlobalTheory.LogKSDiv.KSBasis.ksbBasis_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:40:34.356091+00:00
-- url     : https://prove2.me/theorems/5fc44175-4852-5643-9df4-ff1610ebbcad
-- title:
--   KSBasis: ksb Basis apply
-- statement:
--   The KSBasis construction uses the ksb Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogKSSymPairBasis.lean#L276-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogKSSymPairBasis.lean#L276-L278

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_d8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogKSSymPairBasis
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.KSBasis
open scoped Matrix
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) {R : Type} [CommRing R] (φ : c.F →+* R) {n : ℕ} (e : FlatIx Dw ≃ Fin n)

theorem GlobalTheory.LogKSDiv.KSBasis.ksbBasis_apply (P : PairIx H Dw) : (ksbBasis Dw c φ e P).1 = symPair e P := by sorry
