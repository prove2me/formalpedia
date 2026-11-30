-- Prove2me | Theorems.hex_5a.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mk_eq_of_aeval_78397ca971aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mk_eq_of_aeval_78397ca971aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:22.120374+00:00
-- url     : https://prove2.me/theorems/5a928672-19c3-54b8-93d9-c61e7cac2a3e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mk eq of aeval 78397ca971aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mk eq of aeval 78397ca971aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mk eq of aeval 78397ca971aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mk eq of aeval 78397ca971aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L215-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L215-L226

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mk_eq_of_aeval_78397ca971aa {T : Submonoid (MRingOver S ι)} {F1 F2 t1 t2 : MRing ι}
    (h1 : MvPolynomial.map (Int.castRingHom S) t1 ∈ T) (h2 : MvPolynomial.map (Int.castRingHom S) t2 ∈ T)
    {d : K → ℕ} (hd1 : IsMultiHomog (t2 * F1) d) (hd2 : IsMultiHomog (t1 * F2) d)
    (hv : aeval y (t2 * F1) = aeval y (t1 * F2)) :
    (LocalizedModule.mk (Ideal.Quotient.mk (idealOver y S) (MvPolynomial.map (Int.castRingHom S) F1)) ⟨_, h1⟩ :
      LocalizedModule T _) =
      LocalizedModule.mk (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom S) F2)) ⟨_, h2⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«mk_eq_of_aeval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mk_eq_of_aeval_78397ca971aa
