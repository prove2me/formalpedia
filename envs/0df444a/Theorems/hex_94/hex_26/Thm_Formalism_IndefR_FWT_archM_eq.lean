-- Prove2me | Theorems.hex_94.hex_26.Thm_Formalism_IndefR_FWT_archM_eq
-- name    : Formalism.IndefR.FWT.archM_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:42:47.230395+00:00
-- url     : https://prove2.me/theorems/942656a9-1319-5a31-abc3-e074e0d4cba3
-- title:
--   FWT: arch M eq
-- statement:
--   The FWT construction uses the arch M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L243-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L243-L244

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
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {r : ℕ} {Comp : Type} {X : Comp → Data D.host.E r}

theorem Formalism.IndefR.FWT.archM_eq (V : HSp D) (th : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (h : GA D V) :
    archM V th h = infMat D.sp.cm.sig V.gram th h := by sorry
