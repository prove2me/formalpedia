-- Prove2me | Theorems.hex_ba.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cochain_one_ext_b43ae053d9de
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cochain_one_ext_b43ae053d9de
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:06.175162+00:00
-- url     : https://prove2.me/theorems/bae0dd2c-b200-455a-88a3-9ffa1cd00768
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cochain one ext b43ae053d9de: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cochain one ext b43ae053d9de
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cochain one ext b43ae053d9de construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cochain one ext b43ae053d9de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L34-L39

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cochain_one_ext_b43ae053d9de (S : Type) [CommRing S] {M : Type} [AddCommGroup M] [Module (MRingOver S L) M]
    {x x' : KH.CechC S L M 1} (h : x c01 = x' c01) : x = x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«cochain_one_ext» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cochain_one_ext_b43ae053d9de
