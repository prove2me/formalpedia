-- Prove2me | Theorems.hex_95.hex_4b.Thm_WeilConjectures_Etale_shriekPreservesFLC_split
-- name    : WeilConjectures.Etale.shriekPreservesFLC_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:14:37.287674+00:00
-- url     : https://prove2.me/theorems/954b9aed-9d15-561f-b3ec-8a51315452e6
-- title:
--   Extension by zero along a split étale cover preserves finite local constancy
-- statement:
--   For an étale split cover $\pi$, $\pi_!$ sends finite locally constant sheaves to finite locally constant sheaves.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_52.hex_70.Def_WeilConjectures_Etale_ShriekStrataFiniteLocallyConstant
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}}
variable {π : Y ⟶ X}

theorem WeilConjectures.Etale.shriekPreservesFLC_split [Etale π] (S : SplitCover π) : ShriekPreservesFLC π := by sorry
