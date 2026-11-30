-- Prove2me | Theorems.hex_af.hex_73.Thm_Formalism_IndefR_Fin_PDB_lattice_denom
-- name    : Formalism.IndefR.Fin.PDB.lattice_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:00.413957+00:00
-- url     : https://prove2.me/theorems/af73a205-28f2-569d-ac65-54be480c9f47
-- title:
--   PDB: lattice denom
-- statement:
--   The PDB construction uses the lattice denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L403-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L403-L422

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.IndefR.Fin.PDB.lattice_denom {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (hΛ : Submodule.IsLattice D.host.E Λ) :
    ∃ c : ℕ, 0 < c ∧ ∀ t ∈ Λ, ∀ i, (c : D.host.E) * t i ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by sorry
