-- Prove2me | Theorems.hex_8f.hex_4b.Thm_Formalism_L2_Geo_chern_record
-- name    : Formalism.L2.Geo.chern_record
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:35.04313+00:00
-- url     : https://prove2.me/theorems/8f4be99a-c99a-5212-b32e-50c598166259
-- title:
--   Geo: chern record
-- statement:
--   The Geo construction uses the chern record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean#L197-L206

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}

theorem Formalism.L2.Geo.chern_record (X : DivX D) (κg : X.Lev) (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (U (datW D κg j)).Comp) (hG : CompatibleGeometry X κg U eC) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ D.R.m) (hM : MumfordU (U (datW D κg j))) (la : D.what₂.Tau → Fin D.R.r → ℤ) :
    (U (datW D κg j)).cx.chern (Formalism.DegreeFormula.linRoot (fun τ i => ((la τ (Fin.cast (datW_N D κg j) i) : ℤ) : ℝ)) ^
        Formalism.DegreeFormula.dimFl D.what₂.Tau (datW D κg j).N) =
      ∑ c, ((X.geo.inter (X.Yv j c) (fun _ => X.Lw j c la) : ℤ) : ℝ) := by sorry
