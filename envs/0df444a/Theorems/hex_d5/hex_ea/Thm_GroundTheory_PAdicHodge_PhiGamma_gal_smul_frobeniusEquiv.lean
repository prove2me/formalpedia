-- Prove2me | Theorems.hex_d5.hex_ea.Thm_GroundTheory_PAdicHodge_PhiGamma_gal_smul_frobeniusEquiv
-- name    : GroundTheory.PAdicHodge.PhiGamma.gal_smul_frobeniusEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:48:31.126188+00:00
-- url     : https://prove2.me/theorems/d5ea48b3-8a26-5493-a9f9-2559b16c4e37
-- title:
--   Phi Gamma: gal smul frobenius Equiv
-- statement:
--   The Phi Gamma construction uses the gal smul frobenius Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PhiGammaBase.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PhiGammaBase.lean#L140-L142

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Theorems.hex_a5.hex_de.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_frobeniusEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open WittVector
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiGamma
variable (p : ℕ) [hp : Fact p.Prime]
variable {p} {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.PhiGamma.gal_smul_frobeniusEquiv (σ : Gal(PadicAlgCl p/K)) (x : WC p) :
    σ • WittVector.frobeniusEquiv p (Cb p) x = WittVector.frobeniusEquiv p (Cb p) (σ • x) := by sorry
