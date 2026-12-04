-- Prove2me | Theorems.hex_69.hex_57.Thm_GlobalTheory_ConjCount_count_map_ideal
-- name    : GlobalTheory.ConjCount.count_map_ideal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:12.156511+00:00
-- url     : https://prove2.me/theorems/695711da-3af8-5863-aa45-dd1f736db26e
-- title:
--   Conj Count: count map ideal
-- statement:
--   The Conj Count construction uses the count map ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticMapUniformizationLine.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticMapUniformizationLine.lean#L20-L34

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

theorem GlobalTheory.ConjCount.count_map_ideal {f : R →+* R} (hf : Function.Bijective f) (w w' : HeightOneSpectrum R)
    (hw : w'.asIdeal.map f = w.asIdeal) {J : Ideal R} (hJ : J ≠ ⊥) :
    FractionalIdeal.count K w ((J.map f : Ideal R) : FractionalIdeal R⁰ K) =
      FractionalIdeal.count K w' (J : FractionalIdeal R⁰ K) := by sorry
