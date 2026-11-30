-- Prove2me | Theorems.hex_4c.hex_92.Thm_GlobalTheory_Proof_EqOneOfMembership_iwU_pow_eq_one
-- name    : GlobalTheory.Proof.EqOneOfMembership.iwU_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:31.283127+00:00
-- url     : https://prove2.me/theorems/4c92b430-5b8c-5180-b25a-b7fb317196ee
-- title:
--   Eq One Of Membership: iw U pow eq one
-- statement:
--   The Eq One Of Membership construction uses the iw U pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L127-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L127-L149

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct

theorem GlobalTheory.Proof.EqOneOfMembership.iwU_pow_eq_one {F : Type} [Field F] [NumberField F] {k g : ℕ} (hg : g.Prime)
    {v : HeightOneSpectrum (𝓞 F)} (hv : (g : 𝓞 F) ∈ v.asIdeal)
    {x : GL (Fin k) (v.adicCompletion F)} (hx : x ∈ iwU F k v) (hfin : IsOfFinOrder x) :
    ∃ a : ℕ, x ^ g ^ a = 1 := by sorry
