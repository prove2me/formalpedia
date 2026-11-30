-- Prove2me | Theorems.hex_bb.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_lat_dual
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.Coord.lat_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:03:43.733162+00:00
-- url     : https://prove2.me/theorems/bb499b49-67d4-5f62-adec-8e8f61495c8e
-- title:
--   Coord: lat dual
-- statement:
--   The Coord construction uses the lat dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeSelfDual.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeSelfDual.lean#L39-L53

import Definitions.hex_0d.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_ExistsUnitaryOneDetEq
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_c3.hex_fe.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MajDual
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E}

theorem Formalism.L2.GlobalTheoryTheory.Comp.Coord.lat_dual (K : Coord hc S n) (L : Submodule (𝓞 E) S.V) :
    K.lat (Formalism.HermitianLatticesTheory.dual S.hT L) = dl hc.sig K.J (K.lat L) := by sorry
