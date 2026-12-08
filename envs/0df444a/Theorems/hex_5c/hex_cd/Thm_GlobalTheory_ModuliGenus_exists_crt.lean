-- Prove2me | Theorems.hex_5c.hex_cd.Thm_GlobalTheory_ModuliGenus_exists_crt
-- name    : GlobalTheory.ModuliGenus.exists_crt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T07:07:09.284555+00:00
-- url     : https://prove2.me/theorems/5ccde967-edfa-5b8d-a534-f40d623f2fa7
-- title:
--   Moduli Genus: exists crt
-- statement:
--   The Moduli Genus construction uses the exists crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModuliOfSignatureEq.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModuliOfSignatureEq.lean#L31-L55

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_41.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModuliOfSignatureEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.ModuliGenus

theorem GlobalTheory.ModuliGenus.exists_crt {M : Type} [AddCommGroup M] (k : ℕ → ℕ) (f : ℕ → M) (v : ℕ → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hk : ∀ p ∈ S, (k p).Coprime p) :
    ∃ g : M, ∀ p ∈ S, ∃ e, k p • g = f p + p ^ v p • e := by sorry
