-- Prove2me | Theorems.hex_c7.hex_10.Thm_Formalism_L2_Geo_levInTie_famFlJ
-- name    : Formalism.L2.Geo.levInTie_famFlJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:04.362143+00:00
-- url     : https://prove2.me/theorems/c7106b71-6614-599d-ba2c-b4dcc3a52251
-- title:
--   Geo: lev In Tie fam Fl J
-- statement:
--   The Geo construction uses the lev In Tie fam Fl J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L173-L177

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (D)

theorem Formalism.L2.Geo.levInTie_famFlJ (jc : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (KO : Type) [Field KO]
    [NumberField KO] (eO : 𝓞 KO ≃+* D.what₂.O) (kL : KO →+* D.what₂.LL)
    (kL_eO : ∀ x : 𝓞 KO, kL (x : KO) = D.what₂.OtoLL (eO x)) :
    LevInTie (famFlJ D jc KO eO kL kL_eO) (fun _ _ => True) := by sorry
