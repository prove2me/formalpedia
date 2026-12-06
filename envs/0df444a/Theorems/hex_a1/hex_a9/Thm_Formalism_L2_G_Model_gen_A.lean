-- Prove2me | Theorems.hex_a1.hex_a9.Thm_Formalism_L2_G_Model_gen_A
-- name    : Formalism.L2.G.Model.gen_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:07:21.504045+00:00
-- url     : https://prove2.me/theorems/a1a9e6b1-4e29-5f2e-bbfa-79327293303d
-- title:
--   Model: gen A
-- statement:
--   The Model construction uses the gen A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LaTwTranspose.lean#L97-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LaTwTranspose.lean#L97-L115

import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.gen_A (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (hs : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hhs : ∀ x, IsUnit (hs x).det)
    (F : MvPolynomial (S × Fin (m + 1)) (KK O)) (hF : F ∈ Pol (KK O) (m + 1) d) :
    InA (O := O) F ↔
      thF h m vec hs F ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (hs s)) := by sorry
