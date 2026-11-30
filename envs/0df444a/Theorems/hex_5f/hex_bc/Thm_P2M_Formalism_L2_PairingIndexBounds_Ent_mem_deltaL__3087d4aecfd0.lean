-- Prove2me | Theorems.hex_5f.hex_bc.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_mem_deltaL__3087d4aecfd0
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_mem_deltaL__3087d4aecfd0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:28.526928+00:00
-- url     : https://prove2.me/theorems/5fbc85d6-b2e3-5b4a-b742-85f7deb0c6e7
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent mem delta L  3087d4aecfd0: P2 M Formalism L2 Pairing Index Bounds Ent mem delta L  3087d4aecfd0
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent mem delta L  3087d4aecfd0 construction uses the P2 M Formalism L2 Pairing Index Bounds Ent mem delta L  3087d4aecfd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L62-L64

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_mem_deltaL__3087d4aecfd0 {O K : Type} [CommRing O] [Field K] [Algebra O K] {n : ℕ} {ν : Fin n → ℕ} {g : Matrix (Fin n) (Fin n) K}
    {F : MvPolynomial (Fin n × Fin n) K} :
    F ∈ deltaL O K n ν g ↔ rowAct K g F ∈ (weyl O n n le_rfl ν).map (toK O K) := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«mem_deltaL'» := P2M_Formalism_L2_PairingIndexBounds_Ent_mem_deltaL__3087d4aecfd0
