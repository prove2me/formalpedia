-- Prove2me | Theorems.hex_c2.hex_45.Thm_Formalism_MainNotions_BridgeLemma_geometric_decomposition_maps_perp_into_flag
-- name    : Formalism.MainNotions.BridgeLemma.geometric_decomposition_maps_perp_into_flag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:29.962131+00:00
-- url     : https://prove2.me/theorems/c245c33a-6342-51c5-93b6-606596a005db
-- title:
--   Bridge Lemma: geometric decomposition maps perp into flag
-- statement:
--   The Bridge Lemma construction uses the geometric decomposition maps perp into flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L315-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L315-L387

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}

theorem Formalism.MainNotions.BridgeLemma.geometric_decomposition_maps_perp_into_flag (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E)
    (hA : StrictUp A) (hA' : StrictUp A') (Y : S.V →ₗ[E] S.V) (hdec : GeoDec F F' hj A A' Y) (H1 : Y ∈ LieU S)
    (H2 : ∀ a : Fin j, Y (F.fvec (Fin.castLE hj a)) = geoImg F hj A a)
    (hcase : (j ≤ r ∧ (Matrix.of fun a c : Fin j =>
        S.hT (F.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c))).det ≠ 0) ∨
      (j = r + 1 ∧ ∀ y : S.V, (∀ a, S.hT (F.fvec a) y = 0) → S.hT y y = 0 → y ∈ F.X)) :
    ∀ x ∈ perpS S F.X, Y x ∈ F.X ∧ (j ≤ r → Y x ∈ F.Xa (j - 1)) := by sorry
