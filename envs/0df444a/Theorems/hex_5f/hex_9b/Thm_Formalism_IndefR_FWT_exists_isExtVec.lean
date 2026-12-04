-- Prove2me | Theorems.hex_5f.hex_9b.Thm_Formalism_IndefR_FWT_exists_isExtVec
-- name    : Formalism.IndefR.FWT.exists_isExtVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:40.300131+00:00
-- url     : https://prove2.me/theorems/5f9bbd2e-29ad-5269-82ea-a914914ead93
-- title:
--   FWT: exists is Ext Vec
-- statement:
--   The FWT construction uses the exists is Ext Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L205-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L205-L208

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.FWT.exists_isExtVec {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (h : LowSm M) :
    ∃ v, IsExtVec M v := by sorry
