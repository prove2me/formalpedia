-- Prove2me | Theorems.hex_97.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_hom_aeval_c3b1f91fcd8c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_hom_aeval_c3b1f91fcd8c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:10:37.740771+00:00
-- url     : https://prove2.me/theorems/97e50abf-586e-518e-87fc-ec8e0c6ffb2b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists hom aeval c3b1f91fcd8c: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists hom aeval c3b1f91fcd8c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists hom aeval c3b1f91fcd8c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists hom aeval c3b1f91fcd8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L49-L54

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_hom_aeval_c3b1f91fcd8c {S T : Type*} [CommRing S] [CommRing T] [Algebra ℤ S] [Algebra ℤ T] (φ : S →+* T) (z : (Σ k, ι k) → S) (g : MRing ι) :
    φ (aeval z g) = aeval (fun p => φ (z p)) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«hom_aeval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_hom_aeval_c3b1f91fcd8c
