-- Prove2me | Theorems.hex_bc.hex_6c.Thm_NRR_PrimeConfigurationModel_sites_equivariant
-- name    : NRR.PrimeConfigurationModel.sites_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:50.127331+00:00
-- url     : https://prove2.me/theorems/bc6cece0-cb67-5e94-88a3-7a7bdae39063
-- title:
--   Prime Configuration Model: sites equivariant
-- statement:
--   The Prime Configuration Model construction uses the sites equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L26-L28
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L26-L28

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.sites_equivariant (M : PrimeConfigurationModel hp) :
    IsPrimeEquivariant (hp := hp) M.sites := by sorry
