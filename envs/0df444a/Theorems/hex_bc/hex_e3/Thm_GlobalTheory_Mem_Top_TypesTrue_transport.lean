-- Prove2me | Theorems.hex_bc.hex_e3.Thm_GlobalTheory_Mem_Top_TypesTrue_transport
-- name    : GlobalTheory.Mem.Top.TypesTrue.transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:24.685483+00:00
-- url     : https://prove2.me/theorems/bce3c804-fb7b-5e42-ac9e-69be61d751a2
-- title:
--   Types True: transport
-- statement:
--   The Types True construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean#L137-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean#L137-L150

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
variable {R : Ranks} {H : Host R} {what₂ rows' : Rows.Data R} {N : NData R H what₂} {N' : NData R H rows'}
  {A : NAut N} {A' : NAut N'}
attribute [local instance] factType

theorem GlobalTheory.Mem.Top.TypesTrue.transport {T : NTypes A} {T' : NTypes A'} {P : PiBar H} {W : Omg H} (h : TypesTrue T P W)
    (h' : TypesTrue T' P W) {Γ Pg : Type} [Group Γ] {κ Y : Pg → Type} [∀ p, CommRing (κ p)] (c : Γ → ℂ)
    (Q : Fin 2 → Pg → Prop) (eG : Γ → ∀ p, Y p)
    (act : ∀ (k : Fin 2) (p : Pg), (ZMod (H.g k) ≃+* κ p) → GL (Fin R.r) (ZMod (H.g k)) → Y p)
    (hr : ∃ (eR : Γ ≃* G0g N) (plg : (Σ k : Fin 2, N.PlG k) ≃ Pg) (iso : ∀ kv, ZMod (H.g kv.1) ≃+* κ (plg kv)),
      (∀ g, c g = T.e0.coeff (eR g)) ∧ (∀ kv, Q kv.1 (plg kv)) ∧
        ∀ g kv, eG g (plg kv) = act kv.1 (plg kv) (iso kv) (eR g kv)) :
    ∃ (eR : Γ ≃* G0g N') (plg : (Σ k : Fin 2, N'.PlG k) ≃ Pg) (iso : ∀ kv, ZMod (H.g kv.1) ≃+* κ (plg kv)),
      (∀ g, c g = T'.e0.coeff (eR g)) ∧ (∀ kv, Q kv.1 (plg kv)) ∧
        ∀ g kv, eG g (plg kv) = act kv.1 (plg kv) (iso kv) (eR g kv) := by sorry
