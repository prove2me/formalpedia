-- Prove2me | Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:07:09.402837+00:00
-- url     : https://prove2.me/theorems/ccb0ae83-98c0-5892-b314-2b3928dbe5f3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep lift a77fb64b07a2: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep lift a77fb64b07a2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep lift a77fb64b07a2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres Is Rep lift a77fb64b07a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L331-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L331-L336

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2 {T T' : Submonoid (MRingOver S ι)} (hle : T ≤ T')
    {x : LocalizedModule T (MRingOver S ι ⧸ idealOver y S)} {c : ∀ k, ι k} {s : Ω} {a : K → ℤ}
    (hx : IsRep y S T x c s a) : IsRep y S T' (LocalizedModule.liftOfLE T T' hle x) c s a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«IsRep».«lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
