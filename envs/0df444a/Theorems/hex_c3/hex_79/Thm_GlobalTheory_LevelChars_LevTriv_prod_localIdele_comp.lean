-- Prove2me | Theorems.hex_c3.hex_79.Thm_GlobalTheory_LevelChars_LevTriv_prod_localIdele_comp
-- name    : GlobalTheory.LevelChars.LevTriv.prod_localIdele_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:43:53.127161+00:00
-- url     : https://prove2.me/theorems/c3799e6b-06f3-5585-9031-02c61c337431
-- title:
--   Lev Triv: prod local Idele comp
-- statement:
--   The Lev Triv construction uses the prod local Idele comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdeles.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdeles.lean#L19-L41

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChars
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharTrivialOnCongruenceUnitIdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Filter Topology
open GlobalTheory GlobalTheory.LevelChars GlobalTheory.LevelChars.LevTriv
open Neutral.B1 Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]
open Classical

theorem GlobalTheory.LevelChars.LevTriv.prod_localIdele_comp (z : ∀ v : HeightOneSpectrum (𝓞 L), (v.adicCompletion L)ˣ)
    (F : Finset (HeightOneSpectrum (𝓞 L))) :
    ((∏ v ∈ F, localIdele L v (z v) : Ideles L) : AdeleRing (𝓞 L) L).1 = 1 ∧
    ∀ w, ((∏ v ∈ F, localIdele L v (z v) : Ideles L) : AdeleRing (𝓞 L) L).2 w =
      if w ∈ F then ((z w : (w.adicCompletion L)ˣ) : w.adicCompletion L) else 1 := by sorry
