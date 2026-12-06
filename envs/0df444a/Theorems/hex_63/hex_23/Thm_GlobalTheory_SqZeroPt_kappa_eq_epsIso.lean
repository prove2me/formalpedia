-- Prove2me | Theorems.hex_63.hex_23.Thm_GlobalTheory_SqZeroPt_kappa_eq_epsIso
-- name    : GlobalTheory.SqZeroPt.kappa_eq_epsIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:13.81748+00:00
-- url     : https://prove2.me/theorems/6323a4e0-a57b-53d4-b696-a806e9b4ed52
-- title:
--   Sq Zero Pt: kappa eq eps Iso
-- statement:
--   The Sq Zero Pt construction uses the kappa eq eps Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSurjectiveOntoDual.lean#L19-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSurjectiveOntoDual.lean#L19-L55

import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDual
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
open GlobalTheory.LieVB GlobalTheory.Conormal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroPt

theorem GlobalTheory.SqZeroPt.kappa_eq_epsIso (O : Type) [CommRing O]
    (σ : Γ(conormal (sec (zeroSec O O)), ⊤)) :
    kappa O O σ = toO O ((epsIso O).hom.app ⊤ σ) := by sorry
