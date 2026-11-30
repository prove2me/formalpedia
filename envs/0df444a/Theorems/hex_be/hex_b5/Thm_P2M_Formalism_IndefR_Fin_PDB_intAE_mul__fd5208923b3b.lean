-- Prove2me | Theorems.hex_be.hex_b5.Thm_P2M_Formalism_IndefR_Fin_PDB_intAE_mul__fd5208923b3b
-- name    : P2M_Formalism_IndefR_Fin_PDB_intAE_mul__fd5208923b3b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:40.73471+00:00
-- url     : https://prove2.me/theorems/beb5d896-22fe-5bef-b5af-280a2959ea3d
-- title:
--   P2 M Formalism Indef R Fin PDB int AE mul  fd5208923b3b: P2 M Formalism Indef R Fin PDB int AE mul  fd5208923b3b
-- statement:
--   The P2 M Formalism Indef R Fin PDB int AE mul  fd5208923b3b construction uses the P2 M Formalism Indef R Fin PDB int AE mul  fd5208923b3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L266-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L266-L281

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem P2M_Formalism_IndefR_Fin_PDB_intAE_mul__fd5208923b3b {z z' : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D) (hz' : z' ∈ intAE D) :
    z * z' ∈ intAE D := by sorry

alias «Formalism».«IndefR».«Fin».«PDB».«intAE_mul'» := P2M_Formalism_IndefR_Fin_PDB_intAE_mul__fd5208923b3b
