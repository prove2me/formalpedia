-- Prove2me | Theorems.hex_71.hex_51.Thm_GlobalTheory_KvalAgree_colDet_alt
-- name    : GlobalTheory.KvalAgree.colDet_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:34:09.866122+00:00
-- url     : https://prove2.me/theorems/7151b340-d2c6-5050-889a-6a12f9c4888d
-- title:
--   Kval Agree: col Det alt
-- statement:
--   The Kval Agree construction uses the col Det alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L290-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L290-L299

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl)
variable [NeZero (X.G.P.n' v)]

theorem GlobalTheory.KvalAgree.colDet_alt (s : ZMod (X.G.P.n' v)) (h : ℕ) (J : ℕ → Fin (NN X.G.P.m X.t (j + 1))) :
    colDet X j v (toFin s) h J = 0 ∨ ∃ (e : Fin h ↪o Fin (NN X.G.P.m X.t (j + 1))) (u : ℤˣ),
      colDet X j v (toFin s) h J = ((u : ℤ) : MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) *
        psi (zi X j v) (fi X j v) (product_zeroth_first_parts.minorXZ (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) s h e) := by sorry
