-- Prove2me | Theorems.hex_5e.hex_9f.Thm_UpperTheory_Lit_Bur_Inertia_card_plus_of_congr_Hpk
-- name    : UpperTheory.Lit.Bur.Inertia.card_plus_of_congr_Hpk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:19:59.711737+00:00
-- url     : https://prove2.me/theorems/5e9f8773-44d5-5c9a-841c-c04a692f1d68
-- title:
--   Inertia: card plus of congr Hpk
-- statement:
--   The Inertia construction uses the card plus of congr Hpk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SylvesterInertiaSignFormCongrSplitHermitian.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SylvesterInertiaSignFormCongrSplitHermitian.lean#L9-L16

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_d6.hex_99.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SylvesterInertiaSignFormCongrSplitHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Inertia

theorem UpperTheory.Lit.Bur.Inertia.card_plus_of_congr_Hpk : ∀ {m r : ℕ} (ε : Fin (2 * r + m + 1) → Bool)
    {Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} (h1 : Q * Qi = 1) (h2 : Qi * Q = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.QuantumDeterminants.Hpk m r),
    (Finset.univ.filter fun i => ε i = true).card = m + r := by sorry
