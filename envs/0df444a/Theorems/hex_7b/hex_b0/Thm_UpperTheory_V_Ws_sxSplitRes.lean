-- Prove2me | Theorems.hex_7b.hex_b0.Thm_UpperTheory_V_Ws_sxSplitRes
-- name    : UpperTheory.V.Ws.sxSplitRes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:29:56.356881+00:00
-- url     : https://prove2.me/theorems/7bb030c9-654b-5520-a8ea-80c4c2531a40
-- title:
--   Ws: sx Split Res
-- statement:
--   The Ws construction uses the sx Split Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicExtensionMatrices/SplitRes.lean#L36-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicExtensionMatrices/SplitRes.lean#L36-L86

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_02.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_SplitRes
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.sxSplitRes :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Φ : Fr O Γ} {l : ℕ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {a : O →+* Λ} [IsCO Λ (ResidueField Λ)], Φ.Std l a → Φ.IsRes ((residue Λ).comp a) (Φ.split ((residue Λ).comp a)) ∧ Φ.Lifts a (Φ.split ((residue Λ).comp a)) (Φ.split ((residue Λ).comp a)) := by sorry
