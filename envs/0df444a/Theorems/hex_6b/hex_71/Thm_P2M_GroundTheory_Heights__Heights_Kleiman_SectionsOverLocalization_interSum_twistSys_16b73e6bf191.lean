-- Prove2me | Theorems.hex_6b.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_interSum_twistSys_16b73e6bf191
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_interSum_twistSys_16b73e6bf191
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:43:06.701249+00:00
-- url     : https://prove2.me/theorems/6b711d73-911e-5806-a97f-53858c35be0d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inter Sum twist Sys 16b73e6bf191: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inter Sum twist Sys 16b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inter Sum twist Sys 16b73e6bf191 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inter Sum twist Sys 16b73e6bf191 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L39-L44

import Mathlib
import Definitions.hex_47.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
import Definitions.hex_7b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenRestrictSt
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_interSum_twistSys_16b73e6bf191 (pp : Ideal (Poly S N)) {n : ℕ} (b : Fin n → ℤ) (c : ℕ) :
    interSum pp (fun i => twistSys S x (b i)) c =
      ∑ T : Finset (Fin n), (-1) ^ (n - T.card) * restrLen pp (twistSys S x (∑ i ∈ T, b i + c)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«interSum_twistSys» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_interSum_twistSys_16b73e6bf191
