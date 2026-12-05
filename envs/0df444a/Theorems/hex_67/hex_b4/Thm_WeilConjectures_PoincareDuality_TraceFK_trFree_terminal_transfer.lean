-- Prove2me | Theorems.hex_67.hex_b4.Thm_WeilConjectures_PoincareDuality_TraceFK_trFree_terminal_transfer
-- name    : WeilConjectures.PoincareDuality.TraceFK.trFree_terminal_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:27.299122+00:00
-- url     : https://prove2.me/theorems/67b43b3f-49fc-5d18-80a9-42dd05acf31a
-- title:
--   Transfer of global classes along composite maps
-- statement:
--   The transfer of global classes from the free sheaf on the terminal object is compatible with composition $p$, $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback

open WeilConjectures
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

theorem WeilConjectures.PoincareDuality.TraceFK.trFree_terminal_transfer
    {P Q S : Scheme.{0}} (p : P ⟶ Q) (q : Q ⟶ S)
    (A : SmallEtaleAbelianSheaf P)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ A) :
    let ap := (bcTopIsTerminal p).uniqueUpToIso (termIsTerminal P)
    let aq := (bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q)
    let apq := (bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) (topEtale S) A
        ((freeSheafFunctor (smallEtaleSiteTopology P)).map apq.hom ≫ eP.hom ≫ c) ≫
      (smallEtalePushforwardComp p q).inv.app A =
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) (topEtale S)
      ((smallEtalePushforward p).obj A)
      ((freeSheafFunctor (smallEtaleSiteTopology Q)).map aq.hom ≫ eQ.hom ≫
        betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ (smallEtalePushforward p).map c) := by sorry
