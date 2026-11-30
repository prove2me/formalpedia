-- Prove2me | Theorems.hex_78.hex_e2.Thm_Formalism_IndefR_Fin_PDB_nsmul_pairA_tmul
-- name    : Formalism.IndefR.Fin.PDB.nsmul_pairA_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:26:40.82961+00:00
-- url     : https://prove2.me/theorems/78e2730f-277e-5bb9-b9bc-291e71872de3
-- title:
--   PDB: nsmul pair A tmul
-- statement:
--   The PDB construction uses the nsmul pair A tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L183-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L183-L194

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

theorem Formalism.IndefR.Fin.PDB.nsmul_pairA_tmul (m M : ℕ) (β : Af D.host.F) (z : D.host.E) :
    (m * M) • (pairA D.host.F 0 β ⊗ₜ[D.host.F] z) =
      pairA D.host.F 0 ((m : Af D.host.F) * β) ⊗ₜ[D.host.F] ((M : D.host.E) * z) := by sorry
