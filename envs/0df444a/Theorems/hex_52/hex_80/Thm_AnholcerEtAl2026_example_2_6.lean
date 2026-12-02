-- Prove2me | Theorems.hex_52.hex_80.Thm_AnholcerEtAl2026_example_2_6
-- name    : AnholcerEtAl2026.example_2_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:25:18.679847+00:00
-- url     : https://prove2.me/theorems/5280e4f3-e74e-53ce-8f1f-7d1e10cdd982
-- title:
--   Example 2.6: 12323 is not universal on the path
-- statement:
--   The word $0\,1\,2\,1\,2$ is not universal for the path $0-1-2$; its EFX defect for the arc $2\to1$ is $0$ under the common chronological ranking and $1$ in some profile; and under every common ranking all arcs of the path are EFX.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Example 2.6

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem example_2_6 :
    ¬ Universal (SimpleGraph.pathGraph 3) ([0, 1, 2, 1, 2] : List (Fin 3)) ∧
    efhxDefect ([0, 1, 2, 1, 2] : List (Fin 3)) (fun _ => Fin.revPerm) 1 2 1 = 0 ∧
    (∃ σ, efhxDefect ([0, 1, 2, 1, 2] : List (Fin 3)) σ 1 2 1 = 1) ∧
    ∀ π : Equiv.Perm (Fin 5), ∀ i j, (SimpleGraph.pathGraph 3).Adj i j →
      EFXArc ([0, 1, 2, 1, 2] : List (Fin 3)) (fun _ => π) i j := by sorry

end AnholcerEtAl2026
