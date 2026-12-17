-- Prove2me | Theorems.hex_c8.hex_d2.Thm_GlobalTheory_GrassTopProd_wt_mapDomain
-- name    : GlobalTheory.GrassTopProd.wt_mapDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:48.467635+00:00
-- url     : https://prove2.me/theorems/c8d25a80-0b84-52a0-bb83-45e61da64e7c
-- title:
--   Grass Top Prod: wt map Domain
-- statement:
--   The Grass Top Prod construction uses the wt map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormProdGrassmannianBasisCopies.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormProdGrassmannianBasisCopies.lean#L21-L25

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormProdGrassmannianBasisCopies
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTopProd

theorem GlobalTheory.GrassTopProd.wt_mapDomain {ι κ : Type} (f : ι × ℕ → κ × ℕ) (hf : ∀ x, (f x).2 = x.2) (d : ι × ℕ →₀ ℕ) :
    GlobalTheory.GrassTop.wt (d.mapDomain f) = GlobalTheory.GrassTop.wt d := by sorry
