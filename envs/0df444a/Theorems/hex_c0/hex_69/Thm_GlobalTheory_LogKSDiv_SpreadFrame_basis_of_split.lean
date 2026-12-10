-- Prove2me | Theorems.hex_c0.hex_69.Thm_GlobalTheory_LogKSDiv_SpreadFrame_basis_of_split
-- name    : GlobalTheory.LogKSDiv.SpreadFrame.basis_of_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:39:50.820659+00:00
-- url     : https://prove2.me/theorems/c069e091-9dd2-5192-a8ce-d32c4d491387
-- title:
--   Spread Frame: basis of split
-- statement:
--   The Spread Frame construction uses the basis of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadEigenFrameLieAlgebraToroidalComponen.lean#L113-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadEigenFrameLieAlgebraToroidalComponen.lean#L113-L136

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_5e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadEigenFrameLieAlgebraToroidalComponen
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.SpreadFrame
open scoped Matrix

theorem GlobalTheory.LogKSDiv.SpreadFrame.basis_of_split {S M ι : Type} [CommRing S] [AddCommGroup M] [Module S M] [Fintype ι] [DecidableEq ι]
    (p : ι → Module.End S M) (hsum : ∑ τ, p τ = 1) (W : ι → Submodule S M) (hp1 : ∀ τ m, p τ m ∈ W τ)
    (hp2 : ∀ mm : ι → M, (∀ σ, mm σ ∈ W σ) → ∀ τ, p τ (∑ σ, mm σ) = mm τ)
    {κ : ι → Type} [∀ τ, Fintype (κ τ)] (b : ∀ τ, κ τ → M) (hb : ∀ τ i, b τ i ∈ W τ)
    (hbu : ∀ τ w, w ∈ W τ → ∃! a : κ τ → S, w = ∑ i, a i • b τ i) :
    ∀ v, ∃! a : (Σ τ, κ τ) → S, v = ∑ j, a j • b j.1 j.2 := by sorry
