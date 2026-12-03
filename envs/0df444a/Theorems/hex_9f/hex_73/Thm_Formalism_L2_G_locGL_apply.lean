-- Prove2me | Theorems.hex_9f.hex_73.Thm_Formalism_L2_G_locGL_apply
-- name    : Formalism.L2.G.locGL_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:58:19.636701+00:00
-- url     : https://prove2.me/theorems/9f73ede1-c48a-5bb4-8080-587d710f69ce
-- title:
--   G: loc GL apply
-- statement:
--   The G construction uses the loc GL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/JPMemAwayP.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/JPMemAwayP.lean#L57-L61

import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.L2.G.locGL_apply (σE : E →ₐ[F] E) (J : Matrix n n E) (hJ : IsHerm (σE : E →+* E) J) (hdet : IsUnit J.det)
    (R' : Type) [CommRing R'] [Algebra F R'] (φ : E ⊗[F] R' ≃+* R' × R')
    (hφ : ∀ x, φ (sigR σE R' x) = swapR R' (φ x)) (X : UPts σE J R') :
    locGL σE J hJ hdet R' φ hφ X = bc ((RingHom.fst R' R').comp φ.toRingHom) (X : GL n (E ⊗[F] R')) := by sorry
