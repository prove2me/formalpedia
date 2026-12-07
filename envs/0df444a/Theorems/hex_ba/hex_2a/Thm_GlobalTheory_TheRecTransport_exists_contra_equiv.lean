-- Prove2me | Theorems.hex_ba.hex_2a.Thm_GlobalTheory_TheRecTransport_exists_contra_equiv
-- name    : GlobalTheory.TheRecTransport.exists_contra_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:22.231957+00:00
-- url     : https://prove2.me/theorems/ba2ae144-3fc7-5932-aaf6-9875a7b48731
-- title:
--   The Rec Transport: exists contra equiv
-- statement:
--   The The Rec Transport construction uses the exists contra equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsTheRecOfIsRecLit.lean#L17-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsTheRecOfIsRecLit.lean#L17-L50

import Mathlib
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityUniqueOf
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsCuspidalTwistsCharacters
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymm
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTheRecOfIsRecLit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LocLanglands.FieldCompat GlobalTheory.LocLanglands.TransportGL
open GlobalTheory GlobalTheory.TheRecTransport

theorem GlobalTheory.TheRecTransport.exists_contra_equiv {H H' V V' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (f : H →* H') (f' : H' →* H) (hf : Continuous f) (hf' : Continuous f') (hff : ∀ g, f (f' g) = g)
    (ρ : Representation ℂ H V) (ρ' : Representation ℂ H' V') (e : V ≃ₗ[ℂ] V')
    (he : ∀ g v, e (ρ g v) = ρ' (f g) (e v)) :
    ∃ d : smoothPart ρ.dual ≃ₗ[ℂ] smoothPart ρ'.dual, ∀ g l, d (contra ρ g l) = contra ρ' (f g) (d l) := by sorry
