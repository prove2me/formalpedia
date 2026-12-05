-- Prove2me | Theorems.hex_ae.hex_48.Thm_WeilConjectures_PoincareDuality_TraceFK_supportedTrace_eq_of_refinement_coordinates
-- name    : WeilConjectures.PoincareDuality.TraceFK.supportedTrace_eq_of_refinement_coordinates
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:28:59.027259+00:00
-- url     : https://prove2.me/theorems/ae48a8cf-c640-58cf-8286-ae4e97eeeba3
-- title:
--   Supported traces agree when coordinates agree
-- statement:
--   For two finite models of the same morphism $a$, the supported traces agree on a section if they agree on coordinates at all geometric points.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib
import Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
variable {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
  {a : U ⟶ Y} (ha : a = j ≫ p) [IsOpenImmersion j]
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)
variable [IsAlgClosed K] [IsFinite p] (F : SmallEtaleAbelianSheaf Y)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.supportedTrace_eq_of_refinement_coordinates {U P Q Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U ⟶ Q) (p' : Q ⟶ Y)
    {a : U ⟶ Y} (ha : a = j ≫ p) (ha' : a = j' ≫ p')
    [IsOpenImmersion j] [IsFinite p] [IsOpenImmersion j'] [IsFinite p']
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    (F : SmallEtaleAbelianSheaf Y)
    (m : (smallEtalePushforward p').obj ((shriek j').obj ((smallEtalePullback (j' ≫ p')).obj F)) ⟶
      (smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)))
    (hm : ∀ (x : Y) (t : FibPt a (algPt Y x)),
      (Scheme.pointSmallEtale (algPt Y x)).sheafFiber.map m ≫
        supportedStalkComponent j p (algPt Y x) F (refinementModelPoint j p ha (algPt Y x) t) =
      supportedStalkComponent j' p' (algPt Y x) F (refinementModelPoint j' p' ha' (algPt Y x) t)) :
    m ≫ (supportedTrace j p).app F = (supportedTrace j' p').app F := by sorry
