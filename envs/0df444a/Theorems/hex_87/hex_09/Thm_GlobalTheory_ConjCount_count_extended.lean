-- Prove2me | Theorems.hex_87.hex_09.Thm_GlobalTheory_ConjCount_count_extended
-- name    : GlobalTheory.ConjCount.count_extended
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:07.367106+00:00
-- url     : https://prove2.me/theorems/8709cd37-3b6a-521f-af6c-d977be639d88
-- title:
--   Conj Count: count extended
-- statement:
--   The Conj Count construction uses the count extended property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticMapUniformizationLine.lean#L36-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticMapUniformizationLine.lean#L36-L60

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_40.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ConjCount
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem GlobalTheory.ConjCount.count_extended {f : R →+* R} (hf : Function.Bijective f) (hle : R⁰ ≤ Submonoid.comap f R⁰)
    (w w' : HeightOneSpectrum R) (hw : w'.asIdeal.map f = w.asIdeal) {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    FractionalIdeal.count K w (I.extended K hle) = FractionalIdeal.count K w' I := by sorry
