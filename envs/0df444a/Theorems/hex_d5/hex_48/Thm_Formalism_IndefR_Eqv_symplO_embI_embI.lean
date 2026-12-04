-- Prove2me | Theorems.hex_d5.hex_48.Thm_Formalism_IndefR_Eqv_symplO_embI_embI
-- name    : Formalism.IndefR.Eqv.symplO_embI_embI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:06.158476+00:00
-- url     : https://prove2.me/theorems/d548894a-298a-51c8-a9be-3d02952c738b
-- title:
--   Eqv: sympl O emb I emb I
-- statement:
--   The Eqv construction uses the sympl O emb I emb I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L106-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L106-L132

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.symplO_embI_embI (S T : HSp D) {r : ℕ} {C : Matrix (Fin T.rank) (Fin r) D.host.E} (hC : IsIsoFrame T C)
    (a b : Mx D r S.rank) : symplO S T (embI S T C a) (embI S T C b) = 0 := by sorry
