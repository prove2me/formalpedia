-- Prove2me | Theorems.hex_62.hex_d6.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_zero
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.cj_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:19:49.746003+00:00
-- url     : https://prove2.me/theorems/62d670a5-4a6a-5e3a-ad70-a30633b0c422
-- title:
--   LGen K: cj zero
-- statement:
--   The LGen K construction uses the cj zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKD.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKD.lean#L20-L21

import Definitions.hex_3c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKC
import Definitions.hex_ee.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.Rg.Rsw.L.LGenK.cj_zero {R : Type} [CommRing R] (s : R →+* R) {m p : Type} : cj s (0 : Matrix m p R) = 0 := by sorry
