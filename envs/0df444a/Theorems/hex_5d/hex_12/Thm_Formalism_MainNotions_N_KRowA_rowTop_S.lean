-- Prove2me | Theorems.hex_5d.hex_12.Thm_Formalism_MainNotions_N_KRowA_rowTop_S
-- name    : Formalism.MainNotions.N.KRowA.rowTop_S
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:55:44.543921+00:00
-- url     : https://prove2.me/theorems/5d12d62b-a75c-53b9-85bd-fa1cbf3cadc7
-- title:
--   KRow A: row Top S
-- statement:
--   The KRow A construction uses the row Top S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowLatticeFiniteFree.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowLatticeFiniteFree.lean#L86-L93

import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
import Definitions.hex_74.hex_b5.Def_Formalism_AdmissibleDesigns_IdempotentPartFiniteAndFree
import Definitions.hex_76.hex_00.Def_Formalism_AdmissibleDesigns_PiEquiv2
import Definitions.hex_6a.hex_ad.Def_Formalism_AdmissibleDesigns_RowLatticeFiniteFree
import Theorems.hex_a7.hex_a1.Thm_Formalism_MainNotions_N_K_Topo_rTop_addGroup_RD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
attribute [local instance 2000] K.Topo.fracTopology K.Topo.rTopology
open Formalism.MainNotions.N.K Formalism.MainNotions.N.K.St
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
include hD
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.MainNotions.N.KRowA.rowTop_S :
    haveI := Topo.rTop_addGroup_RD i r π g0 eB e₁ s Dd hD
    KRow.RowTop i dc (KLat.VT (O := D.nd.O i) (RepresentationBoundsCohomology.blk D.R)) (T₁ := FirstSummandSubmodule (D.nd.O i) Dd.e₁) := by sorry
