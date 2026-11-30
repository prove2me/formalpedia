-- Prove2me | Theorems.hex_92.hex_8d.Thm_Formalism_IndefR_NX_RawDat_repl_loc_off
-- name    : Formalism.IndefR.NX.RawDat.repl_loc_off
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:49.81028+00:00
-- url     : https://prove2.me/theorems/928d1dcb-e851-55b9-a2b8-9c5708c8402d
-- title:
--   Raw Dat: repl loc off
-- statement:
--   The Raw Dat construction uses the repl loc off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean#L420-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean#L420-L423

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_dc.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_DisjointSplitLevelPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum Formalism.IndefR.Lev
open scoped TensorProduct ComplexOrder
open Classical
open Formalism Formalism.IndefR Formalism.IndefR.NX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [instance] CoefLat.acg CoefLat.md
variable {S : ExpSet D} {O : Type} [CommRing O] {C : CoefLat S O}
variable (d : RawDat S C) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (eQ : Formalism.L2.DIV.Pl D.host.E → AE D)
  (ΦQ : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ)
  (hdisj : Disjoint Q (S.Pg ∪ S.Pd ∪ S.Pl))
  (hlev : ∀ PP ∈ Q, SplitLevPl S PP)
  (hat : ∀ PP ∈ Q, Formalism.L2.NTheta.IsIdemAt (eQ PP) PP)
  (hidem : IsIdemSum (eTot S (d.P1 ∪ Q) (d.esR Q eQ)) (S.Pg ∪ S.Pd ∪ (d.P1 ∪ Q)))
  (hloc : ∀ PP ∈ Q, ∀ x : WO S.V S.W, ΦQ PP x = ΦQ PP (x.map (cA D (eQ PP) * ·)))
  (R' : Subring ℂ) (hO : ∀ PP ∈ Q, ∀ x, ΦQ PP x ∈ R')
  (φ' : WO S.V S.W → ℂ)
  (hvec : IsThetaAt S.ψ (symplO S.V S.W) (heisO S.ψ S.V S.W) (cA D (eTot S (d.P1 ∪ Q) (d.esR Q eQ)))
      (latO S.V S.W S.ΛV S.ΛW fun _ => True) 1 S.f₀ (PhiTot S (d.P1 ∪ Q) (d.esR Q eQ) (d.ΦlR Q ΦQ)) φ')

theorem Formalism.IndefR.NX.RawDat.repl_loc_off (PP : Formalism.L2.DIV.Pl D.host.E) (hq : PP ∉ Q) :
    (d.repl Q eQ ΦQ hdisj hlev hat hidem hloc R' hO φ' hvec).loc PP = d.loc PP := by sorry
