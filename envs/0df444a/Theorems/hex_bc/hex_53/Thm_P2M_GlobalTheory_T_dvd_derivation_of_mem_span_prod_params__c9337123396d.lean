-- Prove2me | Theorems.hex_bc.hex_53.Thm_P2M_GlobalTheory_T_dvd_derivation_of_mem_span_prod_params__c9337123396d
-- name    : P2M_GlobalTheory_T_dvd_derivation_of_mem_span_prod_params__c9337123396d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:45:47.627203+00:00
-- url     : https://prove2.me/theorems/bc53e96e-1a8a-599b-89be-2850e9185131
-- title:
--   P2 M Global Theory T dvd derivation of mem span prod params  c9337123396d: P2 M Global Theory T dvd derivation of mem span prod params  c9337123396d
-- statement:
--   The P2 M Global Theory T dvd derivation of mem span prod params  c9337123396d construction uses the P2 M Global Theory T dvd derivation of mem span prod params  c9337123396d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdDerivationOfMemSpanProdParamsStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdDerivationOfMemSpanProdParamsStatement.lean#L15-L16

import Mathlib
import Definitions.hex_7f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdDerivationOfMemSpanProdParams
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_bf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdDerivationOfMemSpanProdParamsStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_dvd_derivation_of_mem_span_prod_params__c9337123396d : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing R] (m : ℕ) (r : Fin m → R), ReciprocityTheory.AnForm.R.FinalTheorems.Rsp R m r → ∀ (J : Finset (Fin m)) (D : Derivation ℤ R R), D (∏ j ∈ J, r j) ∈ Ideal.span {∏ j ∈ J, r j} → ∀ j ∈ J, r j ∣ D (r j) := by sorry

alias «GlobalTheory».«T».«dvd_derivation_of_mem_span_prod_params'» := P2M_GlobalTheory_T_dvd_derivation_of_mem_span_prod_params__c9337123396d
