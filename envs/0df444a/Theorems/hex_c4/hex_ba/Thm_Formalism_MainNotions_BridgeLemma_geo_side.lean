-- Prove2me | Theorems.hex_c4.hex_ba.Thm_Formalism_MainNotions_BridgeLemma_geo_side
-- name    : Formalism.MainNotions.BridgeLemma.geo_side
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:02.732671+00:00
-- url     : https://prove2.me/theorems/c4bad54a-6a76-51f1-af9d-08837e9bcff8
-- title:
--   Bridge Lemma: geo side
-- statement:
--   The Bridge Lemma construction uses the geo side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L220-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L220-L275

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)

theorem Formalism.MainNotions.BridgeLemma.geo_side (F : FlagG S r T) (A : Matrix (Fin j) (Fin j) E) (hA : StrictUp A) (Y : S.V →ₗ[E] S.V)
    (H1 : Y ∈ LieU S)
    (H2 : ∀ a : Fin j, Y (F.fvec (Fin.castLE hj a)) = ∑ b, A b a • F.fvec (Fin.castLE hj b))
    (H3 : ∀ x ∈ perpS S F.X, Y x ∈ F.X ∧ (j ≤ r → Y x ∈ F.Xa (j - 1))) :
    Y ∈ F.LieN ∧ F.ell Y = supSum A := by sorry
