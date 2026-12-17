-- Prove2me | Theorems.hex_77.hex_05.Thm_GlobalTheory_MixedLocalChains_FlagFilt_exists_shortExact_cokernel
-- name    : GlobalTheory.MixedLocalChains.FlagFilt.exists_shortExact_cokernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:39:51.523518+00:00
-- url     : https://prove2.me/theorems/77052244-3a26-572b-9063-51f4779afc1b
-- title:
--   Flag Filt: exists short Exact cokernel
-- statement:
--   The Flag Filt construction uses the exists short Exact cokernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationFlagFiltrationExists.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationFlagFiltrationExists.lean#L19-L45

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExists
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.FlagFilt
open GlobalTheory.VB TopologicalSpace

theorem GlobalTheory.MixedLocalChains.FlagFilt.exists_shortExact_cokernel {C : Type*} [Category C] [Abelian C] {L₁ L₂ : ShortComplex C}
    (h₁ : L₁.ShortExact) (h₂ : L₂.ShortExact) (v : L₁ ⟶ L₂) [Mono v.τ₃] :
    ∃ S : ShortComplex C, S.ShortExact ∧ Nonempty (S.X₁ ≅ cokernel v.τ₁) ∧
      Nonempty (S.X₂ ≅ cokernel v.τ₂) ∧ Nonempty (S.X₃ ≅ cokernel v.τ₃) := by sorry
