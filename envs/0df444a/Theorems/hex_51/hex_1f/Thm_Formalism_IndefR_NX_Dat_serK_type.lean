-- Prove2me | Theorems.hex_51.hex_1f.Thm_Formalism_IndefR_NX_Dat_serK_type
-- name    : Formalism.IndefR.NX.Dat.serK_type
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:43.203273+00:00
-- url     : https://prove2.me/theorems/511fb538-efd6-56dd-b7f6-77e6490f9b03
-- title:
--   Dat: ser K type
-- statement:
--   The Dat construction uses the ser K type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean#L476-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean#L476-L478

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

theorem Formalism.IndefR.NX.Dat.serK_type (hF : FockFinComm S) (d : Dat S C) (κ : GA D S.W) (hκ : κ ∈ levG S.W S.βW S.LW)
    (g : GA D S.W) : d.toRawDat.serK (g * κ) = levChi S.W S.βW S.LW κ * d.toRawDat.serK g := by sorry
