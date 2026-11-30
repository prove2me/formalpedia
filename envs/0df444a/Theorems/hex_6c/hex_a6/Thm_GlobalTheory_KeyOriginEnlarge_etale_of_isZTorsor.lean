-- Prove2me | Theorems.hex_6c.hex_a6.Thm_GlobalTheory_KeyOriginEnlarge_etale_of_isZTorsor
-- name    : GlobalTheory.KeyOriginEnlarge.etale_of_isZTorsor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:06.33979+00:00
-- url     : https://prove2.me/theorems/6ca65234-edae-5b46-9ef3-4500379b5275
-- title:
--   Key Origin Enlarge: etale of is ZTorsor
-- statement:
--   The Key Origin Enlarge construction uses the etale of is ZTorsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroClosureEtaleAt.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroClosureEtaleAt.lean#L20-L29

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorExistsPointFiniteSeparable
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_8f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIntegralClosureOverGenericFibreOfEtaleStatement
import Definitions.hex_06.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosurePrimeRegularHeight
import Definitions.hex_2b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayOfIsEtaleAtOffSubmonoidStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfEtaleAwayStatement
import Definitions.hex_f9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroClosureEtaleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginEnlarge

theorem GlobalTheory.KeyOriginEnlarge.etale_of_isZTorsor (B D : Type) [CommRing B] [IsNoetherianRing B] [CommRing D] [Algebra B D]
    (q : ℕ) (hq : 0 < q) (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D))
    (h : GlobalTheory.KeyOriginCut.IsZTorsor B D q act) : Algebra.Etale B D := by sorry
