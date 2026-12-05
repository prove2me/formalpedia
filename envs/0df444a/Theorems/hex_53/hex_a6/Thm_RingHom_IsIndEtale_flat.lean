-- Prove2me | Theorems.hex_53.hex_a6.Thm_RingHom_IsIndEtale_flat
-- name    : RingHom.IsIndEtale.flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:13:58.860823+00:00
-- url     : https://prove2.me/theorems/53a66563-3c43-5028-b3e9-a38a424ef016
-- title:
--   Ind-étale ring maps are flat
-- statement:
--   An ind-étale ring map (a filtered colimit of étale algebras) is flat.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 39.3 (tag 05UT), p. 87. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

open RingHom
open CategoryTheory CategoryTheory.Limits
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

theorem RingHom.IsIndEtale.flat {f : A →+* B} (hf : f.IsIndEtale) : f.Flat := by sorry
