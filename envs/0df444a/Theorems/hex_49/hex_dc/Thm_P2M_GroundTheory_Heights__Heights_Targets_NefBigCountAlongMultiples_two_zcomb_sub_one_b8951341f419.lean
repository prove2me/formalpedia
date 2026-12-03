-- Prove2me | Theorems.hex_49.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_two_zcomb_sub_one_b8951341f419
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_two_zcomb_sub_one_b8951341f419
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:51.589151+00:00
-- url     : https://prove2.me/theorems/49dccd46-7750-5a97-981d-93f086e0f8d9
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples two zcomb sub one b8951341f419: P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples two zcomb sub one b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples two zcomb sub one b8951341f419 construction uses the P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples two zcomb sub one b8951341f419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefBigCountAlongMultiples.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefBigCountAlongMultiples.lean#L17-L26

import Mathlib
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_a8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiplesAmple
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_ca.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefBigCountAlongMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefBigCountAlongMultiples

theorem P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_two_zcomb_sub_one_b8951341f419 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (M : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)
    (q k : ℕ) (hkq : k < q) :
    ((2 : ℕ) • (HermLine.zcomb M (fsH ι) ((q : ℤ) - k * ((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).a - fun _ => (1 : ℤ)) =
      ((2 * (q - k) : ℕ) : ℤ) • M.a + fun _ => ((1 : ℕ) : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefBigCountAlongMultiples».«two_zcomb_sub_one» := P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_two_zcomb_sub_one_b8951341f419
