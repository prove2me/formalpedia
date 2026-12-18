-- Prove2me | Theorems.hex_85.hex_e7.Thm_GlobalTheory_FrobFilt_exists_frob_filtration
-- name    : GlobalTheory.FrobFilt.exists_frob_filtration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:32.493496+00:00
-- url     : https://prove2.me/theorems/85e7642f-d8c0-5a01-8c93-634883bdc705
-- title:
--   Frob Filt: exists frob filtration
-- statement:
--   The Frob Filt construction uses the exists frob filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationChernClassAdditive.lean#L22-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationChernClassAdditive.lean#L22-L71

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Definitions.hex_2b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbeddingStatement
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoEmbeddingExtensionClosedStatement
import Definitions.hex_1a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KilledPresentationExtensionFrobenius
import Definitions.hex_89.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosedStatement
import Definitions.hex_4f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationChernClassAdditive
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.FrobFilt
open GlobalTheory GlobalTheory.FrobFilt

theorem GlobalTheory.FrobFilt.exists_frob_filtration : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (g : Γ(B.X, ⊤)), IsRootOfP p g p → ∀ (r : ℕ) (Qs : Fin (r + 1) → Pres B) (Rs : Fin r → Pres B), IsZero (Qs 0).mod → (∀ i, (Rs i).r = 1) → (∀ i, Kills g (Qs i).mod) → (∀ i, Kills g (Rs i).mod) → (∀ i : Fin r, IsExt (Qs i.castSucc).mod (Qs i.succ).mod (Rs i).mod) → ∃ (Ss : Fin (r + 1) → Pres B) (Rs' : Fin r → Pres B), IsZero (Ss 0).mod ∧ (∀ i, IsFrob p (Qs i).mod (Ss i).mod) ∧ (∀ i, IsFrob p (Rs i).mod (Rs' i).mod) ∧ ∀ i : Fin r, IsExt (Ss i.castSucc).mod (Ss i.succ).mod (Rs' i).mod := by sorry
