-- Prove2me | Theorems.hex_ab.hex_46.Thm_GlobalTheory_AmpleBig_IsLocalFn_card_le_globalSectionsDim_of_localFnOfPowerSection
-- name    : GlobalTheory.AmpleBig.IsLocalFn.card_le_globalSectionsDim_of_localFnOfPowerSection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:12:48.278485+00:00
-- url     : https://prove2.me/theorems/ab468b6a-ddd3-5a9d-8ab4-6ad36bc4e3ac
-- title:
--   Is Local Fn: card le global Sections Dim of local Fn Of Power Section
-- statement:
--   The Is Local Fn construction uses the card le global Sections Dim of local Fn Of Power Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLeGlobalSectionsDimLineBundlePow.lean#L101-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLeGlobalSectionsDimLineBundlePow.lean#L101-L123

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
open GlobalTheory.AmpleBig
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.AmpleBig.IsLocalFn
variable {J : PUnit → L.ι} {V : X.Opens} {h : V ≤ powChart L J} {m n : ℕ} {r r' : Γ(X, V)}

theorem GlobalTheory.AmpleBig.IsLocalFn.card_le_globalSectionsDim_of_localFnOfPowerSection {k : Type} [Field k] [Algebra k Γ(X, ⊤)] [Algebra k Γ(X, V)]
    (hk : ∀ c, algebraMap k Γ(X, V) c = resG X le_top (algebraMap k Γ(X, ⊤) c))
    (hfin : Module.Finite k (coh (twist (structureModule X) (lbPow L n)) 0))
    {ι : Type} [Fintype ι] {f : ι → Γ(X, V)} (hf : LinearIndependent k f)
    (a : ∀ i, IsLocalFn h n (f i)) : Fintype.card ι ≤ lbH0 k (lbPow L n) := by sorry
